module

public import Ecma262.Runtime.ArrayLiteralAudit.Grammar
public import Ecma262.Grammar.SupplementalFailure

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArrayLiteralAudit
open Grammar ASI

private theorem children (change : Refines cfg (.production nt ts ρ xs) result)
    (tag : nt = .ArrayLiteral ∨ nt = .ElementList ∨ nt = .Elision ∨ nt = .SpreadElement) :
    ∃ ys, result = .production nt ts ρ ys ∧ RefinesChildren cfg xs ys := by
  rcases tag with rfl|rfl|rfl|rfl
  all_goals
    cases change with
    | unchanged => exact ⟨_,rfl,(Ecma262.Grammar.RefinesChildren.refl _) _⟩
    | production sub => exact ⟨_,rfl,sub⟩
    | assignment _ _ whereUsed => simp [Supplemental.assignmentContext] at whereUsed

private theorem word (change : RefinesChildren cfg (.terminal t :: xs) ys) :
    ∃ rest, ys = .terminal t :: rest ∧ RefinesChildren cfg xs rest := by
  obtain ⟨_,_,rfl,first,others⟩ := Ecma262.Grammar.RefinesChildren.cons_inv change
  cases first
  exact ⟨_,rfl,others⟩

theorem Elision.restore (gap : Elision x n) (step : Refines cfg x y) (mask : List Bool) :
    Elision (restoreSpans mask y) n := by
  induction gap generalizing y with
  | one comma =>
    obtain ⟨_,rfl,xs⟩ := children step (by simp)
    obtain ⟨_,rfl,rest⟩ := word xs
    cases rest
    exact .one comma
  | next _ comma ih =>
    obtain ⟨_,rfl,xs⟩ := children step (by simp)
    obtain ⟨_,_,rfl,first,more⟩ := Ecma262.Grammar.RefinesChildren.cons_inv xs
    obtain ⟨_,rfl,rest⟩ := word more
    cases rest
    exact .next (ih first) comma

theorem Item.restore (item : Item x path a) (step : Refines cfg x y) (mask : List Bool) :
    ∃ b, Item (restoreSpans mask y) path b := by
  cases item with
  | single ok => exact ⟨_,.single ((Ecma262.Grammar.ASI.refines_restoreSpans_symbol step mask).trans ok)⟩
  | @spread e _ _ _ _ ellipsis ok =>
    obtain ⟨_,rfl,xs⟩ := children step (by simp)
    obtain ⟨_,rfl,more⟩ := word xs
    obtain ⟨_,_,rfl,last,rest⟩ := Ecma262.Grammar.RefinesChildren.cons_inv more
    cases rest
    exact ⟨_,.spread ellipsis ((Ecma262.Grammar.ASI.refines_restoreSpans_symbol last (mask.drop e.length)).trans ok)⟩

theorem Elements.restore (items : Elements x path xs) (step : Refines cfg x y) (mask : List Bool) :
    ∃ ys, Elements (restoreSpans mask y) path ys := by
  induction items generalizing y mask with
  | first item =>
    obtain ⟨_,rfl,nodes⟩ := children step (by simp)
    obtain ⟨_,_,rfl,last,rest⟩ := Ecma262.Grammar.RefinesChildren.cons_inv nodes
    cases rest
    obtain ⟨_,slot⟩ := item.restore last mask
    exact ⟨_,.first slot⟩
  | start gap item =>
    obtain ⟨_,rfl,nodes⟩ := children step (by simp)
    obtain ⟨g,_,rfl,first,more⟩ := Ecma262.Grammar.RefinesChildren.cons_inv nodes
    obtain ⟨_,_,rfl,last,rest⟩ := Ecma262.Grammar.RefinesChildren.cons_inv more
    cases rest
    obtain ⟨_,slot⟩ := item.restore last (mask.drop g.span.length)
    exact ⟨_,.start (gap.restore first mask) slot⟩
  | @more _ _ _ c _ _ _ _ _ comma item ih =>
    obtain ⟨_,rfl,nodes⟩ := children step (by simp)
    obtain ⟨left,_,rfl,prev,more⟩ := Ecma262.Grammar.RefinesChildren.cons_inv nodes
    obtain ⟨_,rfl,next⟩ := word more
    obtain ⟨_,_,rfl,last,rest⟩ := Ecma262.Grammar.RefinesChildren.cons_inv next
    cases rest
    obtain ⟨_,prior⟩ := ih prev mask
    obtain ⟨_,slot⟩ := item.restore last ((mask.drop left.span.length).drop c.length)
    exact ⟨_,.more prior comma slot⟩
  | @middle _ _ _ c _ _ _ _ _ _ _ comma gap item ih =>
    obtain ⟨_,rfl,nodes⟩ := children step (by simp)
    obtain ⟨left,_,rfl,prev,more⟩ := Ecma262.Grammar.RefinesChildren.cons_inv nodes
    obtain ⟨_,rfl,next⟩ := word more
    obtain ⟨g,_,rfl,blank,after⟩ := Ecma262.Grammar.RefinesChildren.cons_inv next
    obtain ⟨_,_,rfl,last,rest⟩ := Ecma262.Grammar.RefinesChildren.cons_inv after
    cases rest
    obtain ⟨_,prior⟩ := ih prev mask
    let middle := (mask.drop left.span.length).drop c.length
    obtain ⟨_,slot⟩ := item.restore last (middle.drop g.span.length)
    exact ⟨_,.middle prior comma (gap.restore blank middle) slot⟩

/-- Supplemental parsing under an AssignmentExpression may change its
children. Reinserting original source spans preserves elision widths
and the operand positions at which the compiler must be invoked. -/
theorem Layout.restore (layout : Layout x path xs) (step : Refines cfg x y) (mask : List Bool) :
    ∃ ys, Layout (restoreSpans mask y) path ys := by
  cases layout with
  | empty lb rb =>
    obtain ⟨_,rfl,nodes⟩ := children step (by simp)
    obtain ⟨_,rfl,more⟩ := word nodes
    obtain ⟨_,rfl,rest⟩ := word more
    cases rest
    exact ⟨_,.empty lb rb⟩
  | @holes l _ _ _ _ _ _ lb gap rb =>
    obtain ⟨_,rfl,nodes⟩ := children step (by simp)
    obtain ⟨_,rfl,more⟩ := word nodes
    obtain ⟨_,_,rfl,blank,next⟩ := Ecma262.Grammar.RefinesChildren.cons_inv more
    obtain ⟨_,rfl,rest⟩ := word next
    cases rest
    exact ⟨_,.holes lb (gap.restore blank (mask.drop l.length)) rb⟩
  | @list l _ _ _ _ _ _ lb items rb =>
    obtain ⟨_,rfl,nodes⟩ := children step (by simp)
    obtain ⟨_,rfl,more⟩ := word nodes
    obtain ⟨_,_,rfl,prev,next⟩ := Ecma262.Grammar.RefinesChildren.cons_inv more
    obtain ⟨_,rfl,rest⟩ := word next
    cases rest
    obtain ⟨_,prior⟩ := items.restore prev (mask.drop l.length)
    exact ⟨_,.list lb prior rb⟩
  | @trailing l _ _ _ _ _ _ _ lb items comma rb =>
    obtain ⟨_,rfl,nodes⟩ := children step (by simp)
    obtain ⟨_,rfl,more⟩ := word nodes
    obtain ⟨_,_,rfl,prev,next⟩ := Ecma262.Grammar.RefinesChildren.cons_inv more
    obtain ⟨_,rfl,after⟩ := word next
    obtain ⟨_,rfl,rest⟩ := word after
    cases rest
    obtain ⟨_,prior⟩ := items.restore prev (mask.drop l.length)
    exact ⟨_,.trailing lb prior comma rb⟩
  | @endGap l _ _ _ c _ _ _ _ _ lb items comma gap rb =>
    obtain ⟨_,rfl,nodes⟩ := children step (by simp)
    obtain ⟨_,rfl,more⟩ := word nodes
    obtain ⟨left,_,rfl,prev,next⟩ := Ecma262.Grammar.RefinesChildren.cons_inv more
    obtain ⟨_,rfl,after⟩ := word next
    obtain ⟨_,_,rfl,blank,last⟩ := Ecma262.Grammar.RefinesChildren.cons_inv after
    obtain ⟨_,rfl,rest⟩ := word last
    cases rest
    obtain ⟨_,prior⟩ := items.restore prev (mask.drop l.length)
    let middle := ((mask.drop l.length).drop left.span.length).drop c.length
    exact ⟨_,.endGap lb prior comma (gap.restore blank middle) rb⟩

theorem fromText (d : RefinedText cfg .ArrayLiteral params source tree) (path : List Nat) :
    ∃ xs, Layout tree path xs := by
  cases d with
  | parsed _ parse _ refined =>
    obtain ⟨xs,layout⟩ := generated parse path
    exact layout.restore refined.refines _

end Ecma262.Runtime.ArrayLiteralAudit
