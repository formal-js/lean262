module

public import Ecma262.Runtime.StatementAudit.Coverage

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit
open Grammar SourceCode ASI SourceAgreement.Localization

variable {c : Config} {n x y : Node} {nt : NT} {atItem path : List Nat} {s : Site}
  {ts us : Grammar.Stream} {ρ σ : Env} {tail : Bool}

theorem Direct.generated (d : Direct x path y atItem) (items : Items c ev x) :
    Chain c ev .StatementListItem y := by
  induction d with
  | first => cases items; assumption
  | prior _ ih => cases items; exact ih (by assumption)
  | last => cases items; assumption

private theorem disjoint (a : nt ∈ leaves) (b : nt ∈ wrappers) : False := by
  simp only [wrappers,List.mem_cons,List.not_mem_nil,or_false] at b
  rcases b with rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction

theorem Focus.evidence (focus : Focus c nt y path tail s) (ch : Chain c ev nt y) :
    ev s.tree := by
  induction focus with
  | leaf m =>
    cases ch with
    | base _ proof => exact proof
    | wrap w => exact False.elim (disjoint m w)
  | next w _ _ ih =>
    cases ch with
    | base m => exact False.elim (disjoint m w)
    | wrap _ _ nested => exact ih nested

theorem Direct.origin (d : Direct x path y atItem) (focus : Focus c .StatementListItem y atItem tail s)
    (parsed : RefinedText c .Script [] src (tree ts us ρ σ x)) :
    Origin c s.tree := by
  cases source parsed with
  | body items => exact focus.evidence (d.generated items)

theorem Origin.invert (h : Origin c (.production nt ts ρ xs)) :
    ∃ u rest ys z marks, Licensed c nt ρ u rest ys ∧
      Refines c (.production nt u ρ ys) z ∧
      Node.production nt ts ρ xs = restoreSpans marks z := by
  obtain ⟨_,z,marks,raw,step,eq⟩ := h
  cases raw with
  | @licensed k v u rest ys p _ _ =>
    have tags : nt = k ∧ ρ = v := by cases step <;> cases eq <;> exact ⟨rfl,rfl⟩
    obtain ⟨rfl,rfl⟩ := tags
    exact ⟨_,_,_,_,_,p,step,eq⟩

end Ecma262.Runtime.StatementAudit
