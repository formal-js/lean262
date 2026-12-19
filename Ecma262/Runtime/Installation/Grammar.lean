module

public import Ecma262.Runtime.Installation.Follow

@[expose] public section

namespace Ecma262.Runtime.Installation
open Grammar Conformance

theorem html_disabled (rule : r ∈ productions cfg nt)
    (isModule : cfg.moduleGoal = true) : htmlProduction nt = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  simp [htmlProduction] at bad
  rcases bad with h|h|h|h|h|h|h|h|h|h|h <;>
    subst nt <;> simp [productions,isModule] at rule

theorem module_rule (rule : r ∈ productions cfg nt) (isModule : cfg.moduleGoal = true) :
    r ∈ productions {cfg with moduleGoal := true} nt := by
  rw [← isModule]
  exact rule

/-- The proof of safe binding boundaries uses the whole containing
derivation, whereas the lexical restrictions use only one production. -/
theorem restrictions (rules : ∀ cfg, Follow.Local cfg) :
    GrammarRestrictions {} := by
  have base (cfg : Config) : ({} : Extensions).rules cfg = productions cfg := by
    funext nt
    simp [Extensions.rules]
  constructor
  · intro cfg r mem
    rw [base] at mem
    exact mem
  · intro cfg nt args stream
    rw [base]
    intro d
    exact (Follow.derive (rules cfg) d true (by simp [Follow.check,Follow.step])
      (by simp [colonNext])).1
  · intro cfg _ goal src suffix
    rw [base]
    intro d
    exact (Follow.derive (rules cfg) d false (by cases goal <;> rfl) (by simp)).1

end Ecma262.Runtime.Installation
