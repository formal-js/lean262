import Ecma262.Runtime.Flatten.Cycle
import Checks.Constructors

namespace Checks.Flatten
open Ecma262 Runtime RealmLayout RealmStages Runtime.Flatten
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

/-- Every initialized profile exposes the two public methods. The
observation covers borrowed calls, early exits and all nested effects. -/
theorem public_methods (p : Policies) (opts : ScriptSyntax.Options) (host : Host)
    (policy : Option Sort.Policy) :
    let r := realm p
    let δ := ecmaDispatch r opts host policy
    ∃ a b : RealmStages.State, Bootstrapped r Checks.RealmLayout.empty {} .concurrent a b ∧
      ∀ mapped : Bool, ∃ fn, Link r b.heap (label mapped) mapped.toNat (.array (op mapped)) fn ∧
        ∀ recv args final out,
          Runs δ b.heap (publicCall r (label mapped) recv args) final out ↔
            ArrayPublic.observe r fn (effect δ r mapped recv args) b.heap final out := by
  intro r δ
  obtain ⟨a,b,boot,rest⟩ := Constructors.initialized p
  have ins : Installed r b.heap := by
    repeat' first | exact rest.1 | obtain ⟨_,rest⟩ := rest
  refine ⟨a,b,boot,fun mapped => ?_⟩
  obtain ⟨fn,link⟩ := ins.functions mapped
  exact ⟨fn,link,fun _ _ _ _ => ins.observed_iff link⟩

/-- Allocate an array and make its first element the array itself.
The unbounded relation distinguishes the two depth cases without
appealing to resource limits of a particular engine. -/
theorem cycle (r : Realm) (opts : ScriptSyntax.Options) (host : Host)
    (policy : Option Sort.Policy) (h : Heap) (free : h.objects o = none) :
    let δ := ecmaDispatch r opts host policy
    ∃ z, Runs δ h (makeCycle r) z (.ok o) ∧
      ∀ target n final out,
        (¬ Runs δ z (ArrayFn.flattenIntoArray r target o 1 n .infinite) final out) ∧
        ∀ d, Runs δ z (ArrayFn.flattenIntoArray r target o 1 n (.finite d)) final out ↔
          Runs δ z (ArrayFn.flattenIntoArray r target o 1 n (.finite 0)) final out := by
  obtain ⟨z,run,self⟩ := make (initial := r) (opts := opts) (host := host) (policy := policy) free r
  exact ⟨z,run,fun _ _ _ _ => ⟨self.infinite,self.finite⟩⟩

end Checks.Flatten
