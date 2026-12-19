module

public import Ecma262.Runtime.StatementAudit.Outstanding

@[expose] public section

namespace Ecma262.Runtime.StatementAudit
open Grammar ScriptSyntax LoopAudit SourceCode

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {r : Realm} {opts : Options} {cfg c : Config} {nt k : NT}
  {ts us : Grammar.Stream} {ρ σ : Env} {xs : List Node} {s : Site} {path atItem : List Nat}
  {x y n : Node}

theorem Request.production (req : Request r n y s k) :
    ∃ ts ρ xs, s.tree = .production k ts ρ xs := by
  obtain ⟨_,_,_,_,_,_,_,_,focus⟩ := req.direct
  exact focus.actual req.tag

theorem Request.statement (req : Request r n y s k) (m : k ∈ immediate) :
    ∃ ts ρ us σ, y = .production .StatementListItem ts ρ [.production .Statement us σ [s.tree]] := by
  obtain ⟨_,_,_,_,_,_,_,_,focus⟩ := req.direct
  obtain ⟨_,_,_,leaf⟩ := req.production
  have pick := focus.immediatePath m leaf
  rw [leaf]
  cases pick with
  | base => contradiction
  | item => exact ⟨_,_,_,_,rfl⟩

theorem Direct.found (d : Direct x path y atItem)
    (root : AnnexC.occurrence n path.reverse = some x) :
    AnnexC.occurrence n atItem.reverse = some y := by
  induction d with
  | first => rw [List.reverse_cons]; exact occurrence_child root rfl
  | prior _ ih => apply ih; rw [List.reverse_cons]; exact occurrence_child root rfl
  | last => rw [List.reverse_cons]; exact occurrence_child root rfl

theorem Focus.found (p : Focus c nt y path tail s)
    (root : AnnexC.occurrence n path.reverse = some y) :
    AnnexC.occurrence n s.path.reverse = some s.tree := by
  induction p with
  | leaf => exact root
  | next _ _ _ ih => apply ih; rw [List.reverse_cons]; exact occurrence_child root rfl

theorem Request.occurrence (req : Request r n y s k) :
    AnnexC.occurrence n s.path.reverse = some s.tree := by
  obtain ⟨_,_,_,_,_,_,rfl,d,focus⟩ := req.direct
  exact focus.found (d.found rfl)

open StrictMode

def Inherit (n : Node) (path : List Nat) (y : Node) :=
  ∀ outer rest, atPath outer n (path.reverse ++ rest) = atPath outer y rest

theorem Inherit.child (parent : Inherit n path (.production nt ts ρ xs))
    (kind : nt ∈ [.Script,.ScriptBody,.StatementList] ++ wrappers)
    (found : xs[i]? = some y) : Inherit n (i::path) y := by
  intro outer rest
  rw [List.reverse_cons,List.append_assoc,parent]
  simp only [List.singleton_append,atPath,Node.children,found]
  simp only [wrappers,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases outer <;> cases y <;> rfl

theorem Direct.inherit_mode (d : Direct x path y atItem) (root : Inherit n path x) :
    Inherit n atItem y := by
  induction d with
  | first => exact root.child (by decide) rfl
  | prior _ ih => exact ih (root.child (by decide) rfl)
  | last => exact root.child (by decide) rfl

theorem Focus.inherit_mode (p : Focus c nt y path tail s) (root : Inherit n path y) :
    Inherit n s.path s.tree := by
  induction p with
  | leaf => exact root
  | next m _ _ ih => exact ih (root.child (List.mem_append_right _ m) rfl)

theorem Request.inheritance (req : Request r n y s k) : Inherit n s.path s.tree := by
  obtain ⟨t,u,a,b,x,_,rfl,d,p⟩ := req.direct
  have root : Inherit (tree t u a b x) [] (tree t u a b x) := by intro outer rest; rfl
  exact p.inherit_mode (d.inherit_mode ((root.child (i := 0) (by decide) rfl).child (by decide) rfl))

theorem Request.strict (req : Request r n y s k) (ordinary : k ≠ .ClassDeclaration) :
    atPath (scriptIsStrict n) n s.path.reverse = some (scriptIsStrict n) := by
  have eq := req.inheritance (scriptIsStrict n) []
  have notExpr : k ≠ .ClassExpression := by
    obtain ⟨_,_,_,_,_,_,_,_,p⟩ := req.direct
    obtain ⟨_,_,_,_,m,h⟩ := p.location
    cases Option.some.inj (h.symm.trans req.tag)
    rintro rfl
    contradiction
  simpa [atPath,mode,req.tag,beq_eq_false_iff_ne.mpr ordinary,beq_eq_false_iff_ne.mpr notExpr] using eq

end Ecma262.Runtime.StatementAudit
