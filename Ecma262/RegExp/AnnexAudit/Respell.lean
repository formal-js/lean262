module

public import Ecma262.Grammar.PatternParameters

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.AnnexAudit
open Grammar Grammar.PatternParameters PatternGrammar

private theorem transported (d : Derivation c (productions c) old rhs ts rest)
    (same : old = new) :
    Priority.obeys (Priority.eligible c) (same ▸ d : Derivation c (productions c) new rhs ts rest) ↔
      Priority.obeys (Priority.eligible c) d := by cases same; rfl

theorem respell_active (d : Parse c nt args ts)
    (same : bindArgs c (fun _ => false) args = bindArgs c (fun _ => false) args') :
    recursivelyOrdered (respell d same) ↔ recursivelyOrdered d := by
  cases d with
  | call _ _ sub _ tail =>
    cases tail
    simp only [respell,recursivelyOrdered,Priority.obeys,and_true]
    apply and_congr
    · rw [same]
    · exact transported sub same

/-- Making an implicit flag explicit with the same value preserves
the complete recursively prioritized parse and its parameters. -/
theorem explicit_named (d : Parse c nt args ts) (value : Bool)
    (agree : supplied .NamedCaptureGroups args = false →
      bindArgs c (fun _ => false) args .NamedCaptureGroups = value) :
    ∃ d' : Parse c nt (args ++ [named value]) ts,
      root d' = root d ∧ (recursivelyOrdered d' ↔ recursivelyOrdered d) := by
  have same : bindArgs c (fun _ => false) args =
      bindArgs c (fun _ => false) (args ++ [named value]) := by
    funext p
    rw [explicit_binding]
    split
    · rename_i h
      rcases h with ⟨rfl,absent⟩
      exact agree absent
    · rfl
  exact ⟨_,respell_root d same,respell_active d same⟩

end Ecma262.RegExp.AnnexAudit
