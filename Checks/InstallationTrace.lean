import Ecma262.Runtime.Installation.Trace
import Checks.RealmAudit

namespace Checks.InstallationTrace
open Ecma262 Runtime RealmLayout RealmStages
open Runtime.RealmAudit Checks.RealmLayout Checks.RealmAudit Runtime.Installation.Trace
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048
set_option maxHeartbeats 80000000

def initial (r : Realm) (s : State) : Bool :=
  (s.heap.objects r.functionProto).isSome && scan none s

def inspectCode (r : Realm) (s : State) : Option Bool :=
  ((Index.plan r).run (Index.start s)).bind fun (_,a) =>
    ((Index.globalPlan r).run a).map fun (_,b) =>
      scan (some r.functionProto) (Index.state b)

theorem inspect_eq (r : Realm) (s : State) :
    inspectCode r s = (checkpoints r s {} .concurrent).map
      (fun (_,b) => scan (some r.functionProto) b) := by
  have core := (Index.plan r).agree (Index.start s)
  rw [Index.start_eq] at core
  unfold inspectCode checkpoints runRest
  rw [← core]
  cases (Index.plan r).run (Index.start s) with
  | none => rfl
  | some pair =>
    obtain ⟨_,a⟩ := pair
    simp only [Option.map_some,Index.unpack,Option.bind_eq_bind,Option.bind_some]
    rw [← (Index.globalPlan r).agree]
    cases (Index.globalPlan r).run a <;> rfl

def checkMode (mode : Bool) (p : Policies) : Bool :=
  let r := realm {p with browser := mode}
  initial r (Certificate.first r) && decide (inspectCode r (Certificate.first r) = some true)

set_option Elab.async false in
private theorem by_mode (b : Bool) : checkMode b (Certificate.representative (checkMode b)) = true := by
  cases b <;> simp only [checkMode,inspectCode,Index.plan_run,throughWeak,
    throughGenerators,sorted_rows] <;> decide +kernel

theorem verified (b : Bool) (p : Policies) : checkMode b p = true :=
  Certificate.all_policies (by_mode b) p

end Checks.InstallationTrace
