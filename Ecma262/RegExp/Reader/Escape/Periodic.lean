module

public import Ecma262.RegExp.Reader.Escape.Periodic.Coverage
public import Ecma262.RegExp.Reader.Escape.Periodic.Grouped

@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.Periodic
open Grammar AnnexMixed.AllModes
set_option maxRecDepth 4096

variable {flags : JSString} {n : Nat} {h : 2*n < 2^53} {a b : Bool} {tree other : Node}

theorem group (valid : Allowed flags) (n : Nat) (a : Bool) : ReadGroup n a flags :=
  pair_parse_modes n a _ _ valid.distinct

/-- An executable witness for every representable input of alternating
line and paragraph separators, all valid modes, and arbitrary parsing
budgets. For the overflow range, the exact result is at most 34 units. -/
theorem complete (valid : Allowed flags) (a : Bool) (n : Nat) (h : 2*n < 2^53)
    (readBudget displayBudget : Nat) :
    ∃ tree s, (totalParsePattern a (inputPairs n h) flags readBudget).val = some tree ∧
      let slots := Slots.mk (inputPairs n h) flags tree a
      (display slots displayBudget).map Subtype.val = some s ∧ EscapePattern slots s ∧
      (2^53 ≤ 12*n → s.val = pairSpelling n ∧ s.val.length ≤ 34) := by
  obtain ⟨t,syntaxOK,read⟩ := reader (src := inputPairs n h) valid a (Mixed.Alternating.admitted n) readBudget
  obtain ⟨out,answer⟩ := Option.isSome_iff_exists.mp (available valid read (group valid n a) displayBudget)
  refine ⟨t,out.val,syntaxOK,congrArg (Option.map Subtype.val) answer,out.property,?_⟩
  intro large
  have rescued := rescue valid read (group valid n a) large displayBudget
  rw [answer] at rescued
  have same : out.val = pairOutput n (by omega) := Option.some.inj rescued
  rw [same]
  exact ⟨rfl,pair_length n (by omega)⟩

/-- The cache key consists only of source and flags. Even for two
different regular expression parse trees and different Annex B choices,
the same spelling is returned and revalidated. -/
theorem replay (valid : Allowed flags)
    (read : Ready ⟨inputPairs n h,flags,tree,a⟩) (read' : Ready ⟨inputPairs n h,flags,other,b⟩)
    {s : JSString} {budget : Nat} (next : Nat)
    (found : (display ⟨inputPairs n h,flags,tree,a⟩ budget).map Subtype.val = some s) :
    (display ⟨inputPairs n h,flags,other,b⟩ next (some s)).map Subtype.val = some s := by
  have same := consistency valid read read' (group valid n a) (group valid n b) budget next
  exact display_reuse (same.symm.trans found)

end Ecma262.RegExp.Reader.Respell.Periodic
