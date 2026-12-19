import Checks.InstallationTrace
import Ecma262.Runtime.ExpressionCoverage.Total.Coverage
import Ecma262.Runtime.DateAudit.Conformance

namespace Checks.HostObligations
open Ecma262 Runtime RealmLayout RealmStages
open Runtime.RealmAudit Checks.RealmLayout Checks.RealmAudit Runtime.Installation.Trace
open Conformance
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

theorem inspected (p : Policies) {a b : State}
    (found : checkpoints (realm p) (Certificate.first (realm p)) {} .concurrent = some (a,b))
    (free : Clear b) :
    Inspected (realm p) empty (Certificate.first (realm p)).heap b.heap := by
  let r := realm p
  have ok := Checks.InstallationTrace.verified p.browser p
  change (Checks.InstallationTrace.initial r (Certificate.first r) && decide (Checks.InstallationTrace.inspectCode r (Certificate.first r) =
    some true)) = true at ok
  rw [Bool.and_eq_true,Checks.InstallationTrace.initial,Bool.and_eq_true,
    decide_eq_true_eq,Checks.InstallationTrace.inspect_eq,found,Option.map_some,Option.some.injEq] at ok
  exact ⟨fun _ => rfl,sound (free_after_errors p 0).1 ok.1.2,sound free ok.2,ok.1.1⟩

/-- These are the obligations formalized for the default installation.
The time zone and the browser's host HTMLDDA feature are explicit
parameters. The installation supplies no internationalization API. -/
theorem default_host (p : Policies) (web : p.browser = true → p.web.enabled = true)
    (dates : DateHost (realm p)) (ref : LocaleAPI) :
    let r := realm p
    let mid := (Certificate.first r).heap
    ∃ a b : State, Bootstrapped r empty {} .concurrent a b ∧
      StandardObjects.InitialState r empty a.heap b.heap r.globalObject
        (StandardObjects.options {} false false false) ∧
      ∃ s : Stages r empty mid b.heap,
        Obligations (Installation.profile r web) {} (stageDispatch r) runtimeReader
          empty b.heap (trace s) 2 ref none (locale r) := by
  intro r mid
  obtain ⟨a,b,found,_,_,optional⟩ := Certificate.observations p
  have cert := certificate p
  change Runtime.RealmAudit.inspect r (Certificate.first r) = _ at cert
  unfold Runtime.RealmAudit.inspect at cert
  rw [found,Option.map_some,Option.some.injEq] at cert
  have one := execution p 0
  have clear := (free_after_errors p 0).1
  have start := bootstrap r (Certificate.first r) empty one clear {} .concurrent found
  have post := report_sound (before := empty) (fun _ => rfl) (intrinsic_injective p 0) cert
  obtain ⟨_,owned,modules,scripts⟩ :=
    frame (s := Certificate.first r) (initialOwners p) (universal p) found
  have init := Installation.standard web (Runtime.SourceTotal.coverage _) start owned
    (modules.trans (by rfl')) (scripts.trans (by rfl')) optional
  have s : Stages r empty mid b.heap := ⟨one,finish_run clear found⟩
  exact ⟨a,b,start,post,s,obligations s (inspected p found start.free) web ref dates init⟩

theorem utc (p : Policies) (web : p.browser = true → p.web.enabled = true) (ref : LocaleAPI) :
    let r := realm {p with timeZone := TimeZone.utcOnly,timeZoneName := fun _ => none}
    ∃ b : State, ∃ s : Stages r empty (Certificate.first r).heap b.heap,
      Obligations (Installation.profile r web) {} (stageDispatch r) runtimeReader
        empty b.heap (trace s) 2 ref none (locale r) := by
  obtain ⟨_,b,_,_,s,result⟩ := default_host
    {p with timeZone := TimeZone.utcOnly,timeZoneName := fun _ => none}
    web (Runtime.DateAudit.utc p 0) ref
  exact ⟨b,s,result⟩

end Checks.HostObligations
