module

public import Ecma262.Runtime.Bindings

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime
namespace BindingDomain

/-- These methods have no specified result on the indicated record
types. In particular they cannot produce a language-level exception. -/
private def ReadEvidence (h h' : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _, .readEnv id, out => ∃ e, h.envs id = some e ∧ h' = h ∧ out = .ok e
  | _, .resolve none, _ => False
  | _, _, _ => True

private theorem evidence {cmd : Command α} (step : Executes δ h cmd h' out) :
    ReadEvidence h h' cmd out := by
  cases step <;> try exact True.intro
  case readEnv e => exact ⟨_,e,rfl,rfl⟩

theorem declarative_this (env : Declarative) :
    ¬ Runs δ h (getThisBinding (.declarative env)) h' out := Ecma262.Runtime.Runs.not_required

theorem object_this (env : ObjectEnv) :
    ¬ Runs δ h (getThisBinding (.object env)) h' out := Ecma262.Runtime.Runs.not_required

theorem object_immutable (found : h.envs eid = some (.object env)) :
    ¬ Runs δ h (createBinding eid name (.immutableBinding strict)) h' out := by
  intro run
  cases run with
  | step cmd tail =>
    obtain ⟨e,entry,rfl,rfl⟩ := evidence cmd
    rw [found] at entry
    cases entry
    exact Ecma262.Runtime.Runs.not_required tail

theorem module_delete (found : h.envs eid = some (.module env)) :
    ¬ Runs δ h (deleteBinding eid name) h' out := by
  intro run
  cases run with
  | step cmd tail =>
    obtain ⟨e,entry,rfl,rfl⟩ := evidence cmd
    rw [found] at entry
    cases entry
    exact Ecma262.Runtime.Runs.not_required tail

end BindingDomain
end Ecma262.Runtime
