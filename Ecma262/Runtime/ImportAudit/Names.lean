module

public import Ecma262.Runtime.ImportAudit.Module

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ImportAudit
open Grammar Declarations SourceCode

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

private theorem join_flat {f : α → ModuleResult β} {g : β → List γ} {xs ys : List α}
    {as bs : List γ}
    (left : (do return (← xs.mapM f).flatMap g : ModuleResult (List γ)) = .ok as)
    (right : (do return (← ys.mapM f).flatMap g : ModuleResult (List γ)) = .ok bs) :
    (do return (← (xs ++ ys).mapM f).flatMap g : ModuleResult (List γ)) = .ok (as ++ bs) := by
  simp only [List.mapM_append,Bind.bind,pure,Except.bind,Except.pure] at *
  split at left <;> try contradiction
  split at right <;> try contradiction
  cases left; cases right
  simp_all

private theorem append_names {xs ys : List Node}
    (ok : namesOf (xs ++ ys) = .ok ns) :
    ∃ a b, namesOf xs = .ok a ∧ namesOf ys = .ok b ∧ ns = a ++ b := by
  simp only [namesOf,List.mapM_append,Bind.bind,pure,Except.bind,Except.pure] at *
  cases left : xs.mapM boundNames <;> simp only [left] at ok <;> try contradiction
  cases right : ys.mapM boundNames <;> simp only [right] at ok <;> try contradiction
  cases ok
  exact ⟨_,_,rfl,rfl,List.flatten_append⟩

private theorem combine {a b : Branch} (left : ConsistentRow (a.node .ModuleItemList) xs)
    (right : ConsistentRow (b.node .ModuleItem) ys) (ts : Stream) (ρ : Env) :
    ConsistentRow (.production .ModuleItemList ts ρ [a.node .ModuleItemList,b.node .ModuleItem])
      (xs ++ ys) := by
  let x := a.node .ModuleItemList
  let y := b.node .ModuleItem
  let tree := Node.production .ModuleItemList ts ρ [x,y]
  have syntax_eq : moduleSyntax tree =
      (do return (← moduleSyntax x).append (← moduleSyntax y)) := rfl
  have scope_eq : scopes tree = (do return (← scopes x).append (← scopes y)) := rfl
  have splitEntries {m} (parsed : moduleSyntax tree = .ok m) :
      ∃ l r, moduleSyntax x = .ok l ∧ moduleSyntax y = .ok r ∧ m = l.append r := by
    rw [syntax_eq] at parsed
    simp only [Bind.bind,pure,Except.bind,Except.pure] at parsed
    split at parsed <;> try contradiction
    split at parsed <;> try contradiction
    cases parsed
    exact ⟨_,_,by assumption,by assumption,rfl⟩
  constructor
  · intro m ok
    obtain ⟨_,_,l,r,rfl⟩ := splitEntries ok
    exact join_flat (f := check) (g := ModuleSyntax.imports) (left.entries _ l) (right.entries _ r)
  · intro m ns ok valid
    obtain ⟨l,r,sl,sr,rfl⟩ := splitEntries ok
    change lexicallyDeclaredNames tree = .ok ns at valid
    simp only [lexicallyDeclaredNames,scope_eq,Bind.bind,pure,Except.bind,Except.pure] at valid
    cases lx : scopes x <;> simp only [lx] at valid <;> try contradiction
    cases ly : scopes y <;> simp only [ly] at valid <;> try contradiction
    simp only [Scopes.append,Scope.append] at valid
    obtain ⟨as,bs,la,lb,rfl⟩ := append_names valid
    have na : lexicallyDeclaredNames x = .ok as := by
      unfold lexicallyDeclaredNames; rw [lx]; exact la
    have nb : lexicallyDeclaredNames y = .ok bs := by
      unfold lexicallyDeclaredNames; rw [ly]; exact lb
    simp only [ModuleSyntax.append,importedLocalNames,List.map_append]
    exact (left.lexical _ _ sl na).append (right.lexical _ _ sr nb)

theorem Rows.consistent (list : Rows b xs) : ConsistentRow (b.node .ModuleItemList) xs := by
  induction list with
  | first item => exact ⟨item.consistent.entries,item.consistent.lexical⟩
  | more _ item ih => exact combine ih item.consistent _ _

theorem Module.consistent (layout : Module tree xs) : ConsistentRow tree xs := by
  cases layout with
  | empty =>
    constructor
    · intro m ok; cases ok; rfl
    · intro m ns ok _; cases ok; exact List.nil_sublist _
  | body list => exact ⟨list.consistent.entries,list.consistent.lexical⟩

theorem Module.names (layout : Module tree xs) (ok : checkTopLevel .module tree = .ok ())
    (parsed : moduleSyntax tree = .ok m) :
    records xs = .ok m.imports ∧ (importedLocalNames m.imports).Nodup := by
  obtain ⟨entries,eq,valid⟩ := validateNames ok
  cases Except.ok.inj (parsed.symm.trans eq)
  refine ⟨layout.consistent.entries _ parsed,?_⟩
  unfold ModuleBody.validateNames at valid
  cases lex : lexicallyDeclaredNames tree with
  | error e => rw [lex] at valid; cases e <;> contradiction
  | ok names =>
    rw [lex] at valid
    cases vars : varDeclaredNames tree with
    | error e => rw [vars] at valid; cases e <;> contradiction
    | ok others =>
      rw [vars] at valid
      cases allowed : m.validNames names others with
      | false =>
        simp only [Bind.bind,Except.bind,pure,Except.pure,allowed] at valid
        contradiction
      | true =>
        simp only [ModuleSyntax.validNames,Bool.and_eq_true,decide_eq_true_eq] at allowed
        exact List.Nodup.sublist (layout.consistent.lexical _ _ parsed lex) allowed.1.1.1

end Ecma262.Runtime.ImportAudit
