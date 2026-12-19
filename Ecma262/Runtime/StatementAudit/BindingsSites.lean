module

public import Ecma262.Runtime.StatementAudit.BindingsGrammar

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Bindings
open Grammar ASI ScriptSyntax SourceCode SourceAgreement.Localization
open DeclarationAudit (listNT entryNT Entries names)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {c : Config} {r : Realm} {opts : Options} {src : Source} {n x y : Node} {s : Site}
    {nt k : NT} {ts us a b : Stream} {ρ σ : Env} {xs ys : List Node}
    {path : List Nat} {v : Bool}

open StatementErrors

private def validParent (nt : NT) (row : Rule) : Bool :=
  match row.rhs with
  | [.call k _] =>
    (k != .LexicalDeclaration || nt == .Declaration) &&
    (k != .Declaration || nt == .StatementListItem) && k != .StatementListItem
  | _ => false

private theorem parents (w : nt ∈ wrappers) (edge : Edge c nt ρ k σ) :
    (k = .LexicalDeclaration → nt = .Declaration) ∧
    (k = .Declaration → nt = .StatementListItem) ∧ k ≠ .StatementListItem := by
  have table : (productions c nt).all (validParent nt) = true := by
    simp only [wrappers,List.mem_cons,List.not_mem_nil,or_false] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  obtain ⟨row,m,args,eq,_⟩ := edge
  have good := List.all_eq_true.mp table row m
  simp [validParent,eq] at good
  exact ⟨fun h => good.1.1.resolve_left (by simp [h]),fun h =>
    good.1.2.resolve_left (by simp [h]),good.2⟩

private inductive LexicalPath (span : Stream) (env : Env) (children : List Node) : NT → Node → Prop
  | base : LexicalPath span env children .LexicalDeclaration (.production .LexicalDeclaration span env children)
  | decl {ts : Stream} {ρ : Env} : LexicalPath span env children .Declaration (.production .Declaration ts ρ [.production .LexicalDeclaration span env children])
  | item {ts us : Stream} {ρ σ : Env} : LexicalPath span env children .StatementListItem
      (.production .StatementListItem ts ρ [.production .Declaration us σ [.production .LexicalDeclaration span env children]])

private theorem lexicalPath (p : Focus c nt y path tail s)
    (leaf : s.tree = .production .LexicalDeclaration ts ρ xs) : LexicalPath ts ρ xs nt y := by
  induction p with
  | leaf => cases leaf; exact .base
  | next w edge _ ih =>
    obtain ⟨first,second,last⟩ := parents w edge
    cases ih leaf with
    | base => cases first rfl; exact .decl
    | decl => cases second rfl; exact .item
    | item => exact False.elim (last rfl)

/-- The generated wrapper path to a lexical declaration is identical
at script and block level. No top-level using restriction is needed. -/
theorem lexical_wrapper (p : Focus c .StatementListItem y path tail s)
    (sym : s.tree.symbol = some .LexicalDeclaration) :
    ∃ ts ρ us σ, y = .production .StatementListItem ts ρ [.production .Declaration us σ [s.tree]] := by
  obtain ⟨_,_,_,leaf⟩ := p.actual sym
  have form := lexicalPath p leaf
  rw [leaf]
  cases form
  exact ⟨_,_,_,_,rfl⟩

theorem lexical_item (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .LexicalDeclaration) :
    (∃ ts ρ us σ, y = .production .StatementListItem ts ρ [.production .Declaration us σ [s.tree]]) ∧
      containsUsing s.tree = false := by
  obtain ⟨ts,us,ρ,σ,x,pos,rfl,d,p⟩ := req.direct
  have kind : x.symbol = some .StatementList := by cases d <;> rfl
  have no := Ecma262.Runtime.StatementAudit.Direct.containsUsing_false d (no_using ok kind)
  obtain ⟨_,_,_,leaf⟩ := req.production
  have form := lexicalPath p leaf
  rw [leaf]
  cases form
  refine ⟨⟨_,_,_,_,rfl⟩,?_⟩
  change ((containsUsing _ || false) || false) = false at no
  simpa using no

end Ecma262.Runtime.StatementAudit.Bindings
