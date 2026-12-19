import Checks.Constructors
import Ecma262.Runtime.SymbolAudit.Persistence

namespace Checks.Registry
open Ecma262 Runtime RealmStages RealmLayout
open Runtime.Identity Runtime.SymbolAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

/-- The same starting heap supplies the actual Symbol constructor and
the installed registry functions. There is no restriction on subsequent
programs, on nested hooks or on their kinds of completion. -/
theorem initialization (policies : Policies) :
    let r := realm policies
    ∃ a b : State, Bootstrapped r Checks.RealmLayout.empty {} .concurrent a b ∧
      FundamentalConstructors.Installed r b.heap .symbol ∧ Installed r b.heap ∧
      Valid b.heap ∧
      ∀ {α} {δ : Dispatch} {p : Program α} {f out}, Runs δ b.heap p f out →
        Valid f ∧ (f.registry.map RegistryEntry.key).Nodup ∧
        ∀ s, b.heap.symbolAllocated s = true →
          bySymbol f s = bySymbol b.heap s ∧
          Runs δ f (canBeHeldWeakly (.symbol s)) f (.ok (language b.heap (.symbol s))) := by
  intro r
  obtain ⟨a,b,boot,_,_,fund,rest⟩ := Constructors.initialized policies
  have ins : Installed r b.heap := by
    repeat' first | exact rest.1 | obtain ⟨_,rest⟩ := rest
  obtain ⟨ok,keys⟩ := registry_from_empty rfl rfl boot.run
  refine ⟨a,b,boot,fund .symbol,ins,ok,?_⟩
  intro α δ p f out run
  exact ⟨ok.preserved run,no_duplicate_keys keys run,
    fun _ used => ⟨stable_key used run,weak_stable used run δ⟩⟩

end Checks.Registry
