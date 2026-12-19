import Checks.Constructors
import Checks.ScriptBranchRealm
import Ecma262.Runtime.Tail.Resources.ForwardingRoundTrip

namespace Checks.TailForwarding
open Ecma262 Runtime Runtime.Tail.Resources
open Runtime.RealmLayout Runtime.RealmStages Runtime.RealmAudit
open Checks.RealmLayout Checks.RealmAudit
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048
set_option maxHeartbeats 32000000

private def browserCheck (p : Policies) :=
  let r := realm {p with browser := true}
  decide (Checks.ScriptBranch.inspect r (Certificate.first r) = some true)

set_option Elab.async false in
private theorem browserVerified :
    browserCheck (Certificate.representative browserCheck) = true := by
  simp only [browserCheck,Checks.ScriptBranch.inspect,Index.plan_run,throughWeak,
    throughGenerators,sorted_rows]
  decide +kernel

theorem available (p : Policies) :
    let r := realm p
    ∃ a b k actor ctx, Bootstrapped r empty {} .concurrent a b ∧
      b.heap.contexts = [ctx] ∧ Forwarding.Public ⟨r,actor⟩ b.heap ∧
      GeneratorFunctions.Family r b.heap false ∧ Lexical.Room b.heap k := by
  intro r
  obtain ⟨a,b,found,_,_,_⟩ := Certificate.observations p
  have inspect : Checks.ScriptBranch.inspect r (Certificate.first r) = some true := by
    cases test : p.browser with
    | false =>
      have pass := Certificate.all_policies Checks.ScriptBranch.verified p
      simp only [Checks.ScriptBranch.test,←test,decide_eq_true_eq] at pass
      exact pass
    | true =>
      have pass := Certificate.all_policies browserVerified p
      have same : {p with browser := true} = p := by rw [←test]
      simp only [browserCheck,same,decide_eq_true_eq] at pass
      exact pass
  rw [Checks.ScriptBranch.correspondence,found,Option.map_some,Option.some.injEq] at inspect
  have ok := Checks.Constructors.verified p.browser p
  change decide (Checks.Constructors.inspectCode r (Certificate.first r) = some true) = true at ok
  rw [decide_eq_true_eq,Checks.Constructors.inspect_eq,found,Option.map_some,Option.some.injEq] at ok
  have boot := RealmStages.bootstrap r (Certificate.first r) empty
    (Checks.RealmStages.execution p 0) (Checks.RealmStages.free_after_errors p 0).1 {} .concurrent found
  have owner := (frame (s := Certificate.first r) (initialOwners p) (universal p) found).2.1
  simp only [Checks.Constructors.all,Bool.and_eq_true,and_assoc] at ok
  obtain ⟨_,_,_,_,functions,_,_,_,_,_,_,_,_,_,_,_,_,_,_,generators,_⟩ := ok
  have installed := Runtime.FunctionPrototype.sound owner functions
  obtain ⟨fn,actor⟩ := installed.methods .call
  obtain ⟨k,space,_⟩ := ScriptBranch.space_after boot.run (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) boot.free
  have length := (Checks.ScriptBranch.sound owner inspect).1
  obtain ⟨ctx,top⟩ := List.length_eq_one_iff.mp length
  exact ⟨a,b,k,fn,ctx,boot,top,⟨installed,actor⟩,GeneratorFunctions.sound owner generators false,space⟩

end Checks.TailForwarding
