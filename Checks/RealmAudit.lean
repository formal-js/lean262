import Ecma262.Runtime.RealmAudit.Index
import Checks.RealmStages

namespace Checks.RealmAudit
open Ecma262 Ecma262.Runtime Ecma262.Runtime.RealmLayout Ecma262.Runtime.RealmStages
open Ecma262.Runtime.StandardObjects Ecma262.Runtime.RealmAudit
open Checks.RealmLayout Checks.RealmStages

set_option maxRecDepth 65536
set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000

def inspectDefault (p : Policies) : Option Report :=
  let r := realm p
  inspect r (fromErrors r (registered r) 1000)

/-- For either Annex B mode and arbitrary implementation policies, the
certificate gives the intermediate and final heaps required by the
standard built-in objects contract. -/
theorem initialized_of_certificate (p : Policies)
    (pass : inspectDefault p = some (expected (realm p) defaults)) :
    let r := realm p
    ∃ a b : State, Bootstrapped r empty {} .concurrent a b ∧
      ∃ ready, Initialized r {} false false false (stageDispatch r)
        empty a.heap ready b.heap b.heap r.globalObject :=
  initialized_of_report (s := fromErrors (realm p) (registered (realm p)) 1000)
    (fun _ => rfl) (intrinsic_injective p 0)
    (execution p 0) (free_after_errors p 0).1 pass

def testDefault (p : Policies) : Bool :=
  let r := realm p
  Index.verifyDefault r (fromErrors r (registered r) 1000)

theorem universal (p : Policies) : testDefault p = true :=
  (Certificate.valid p).1

set_option maxHeartbeats 9000000

def initialAddresses := (List.range 129 ++ [1000,1001]).map ObjectId.mk

/-- Check exactly the candidate addresses at the first checkpoint.
The existing frame theorem excludes all other natural addresses. -/
theorem initialOwners (p : Policies) :
    let r := realm p
    Index.AllOwned r (fromErrors r (registered r) 1000).heap := by
  intro r
  have stamped :
      owners r (fromErrors r (registered r) 1000).heap initialAddresses =
        initialAddresses.map (fun _ => some r) := by rfl'
  intro i c found callable
  by_cases inside : i ∈ initialAddresses
  · exact owned stamped i inside c found callable
  have outside : 129 ≤ i.id ∧ (i.id < 1000 ∨ 1002 ≤ i.id) := by
    cases i with
    | mk n =>
      have notMem : n ∉ List.range 129 ++ [1000,1001] :=
        fun h => inside (List.mem_map_of_mem h)
      simp only [List.mem_append,List.mem_range,List.mem_cons,List.not_mem_nil] at notMem
      dsimp only
      omega
  have absent := through_outside p 0 (registered r) 1000 i (above p 0 i outside.1) outside.2
  change (throughErrors (realm p) (registered r) 1000).objects i = some c at found
  rw [absent] at found
  contradiction

/-- A complete report for the actual two checkpoints and arbitrary host
policies, including the environment and each callable's creation realm. -/
theorem certificate (p : Policies) :
    inspectDefault p = some (expected (realm p) defaults) :=
  Index.certificate (s := fromErrors (realm p) (registered (realm p)) 1000)
    (initialOwners p) (universal p)

/-- Execution from the empty heap supplies all snapshots of Initialized. -/
theorem initialized_default (p : Policies) :
    let r := realm p
    ∃ a b : State, Bootstrapped r empty {} .concurrent a b ∧
      ∃ ready, Initialized r {} false false false (stageDispatch r)
        empty a.heap ready b.heap b.heap r.globalObject :=
  initialized_of_certificate p (certificate p)

theorem postcondition (p : Policies) :
    let r := realm p
    ∃ a b : State, Bootstrapped r empty {} .concurrent a b ∧
      InitialState r empty a.heap b.heap r.globalObject (options {} false false false) := by
  obtain ⟨a,b,runs,_,init⟩ := initialized_default p
  exact ⟨a,b,runs,init.checked⟩

/-- Transfer the owner and record-map invariants from the indexed
interpreter to both original heap snapshots. -/
theorem frame {r : Realm} {s a b : State} (owned : Index.AllOwned r s.heap)
    (ok : Index.verifyDefault r s = true) (actual : checkpoints r s {} .concurrent = some (a,b)) :
    Index.AllOwned r a.heap ∧ Index.AllOwned r b.heap ∧
      b.heap.modules = s.heap.modules ∧ b.heap.scripts = s.heap.scripts := by
  have good : Index.Ready r s.heap (Index.start s) := by
    unfold Index.Ready
    rw [Index.start_eq]
    exact ⟨fun _ => owned,(fun bad => by contradiction),rfl,rfl⟩
  have eq := (Index.plan r).agree (Index.start s)
  rw [Index.start_eq] at eq
  unfold checkpoints runRest at actual
  rw [← eq] at actual
  unfold Index.verifyDefault at ok
  cases core : (Index.plan r).run (Index.start s) with
  | none => simp [core] at ok
  | some result =>
    obtain ⟨x,v⟩ := result
    have coreReady := (Index.plan r).safe _ _ _ good core
    simp only [core,Option.map_some,Index.unpack,Option.bind_eq_bind,Option.bind_some] at actual
    rw [← (Index.globalPlan r).agree] at actual
    cases gl : (Index.globalPlan r).run v with
    | none => simp [core,gl] at ok
    | some output =>
      obtain ⟨y,w⟩ := output
      have finalReady := (Index.globalPlan r).safe _ _ _ coreReady gl
      simp only [core,gl,Option.any_some,Bool.and_eq_true_iff] at ok
      rw [gl] at actual
      cases actual
      exact ⟨coreReady.1 ok.1.1.1,finalReady.1 ok.1.1.2,finalReady.2.2⟩

/-- The final optional-property check, standard built-in metadata and initialization
execution share the same snapshots. Neither the module map nor the script
map has acquired any entries. -/
theorem installation (p : Policies) :
    let r := realm p
    ∃ a b : State, Bootstrapped r empty {} .concurrent a b ∧
      InitialState r empty a.heap b.heap r.globalObject (options {} false false false) ∧
      Index.AllOwned r a.heap ∧ Index.AllOwned r b.heap ∧
      b.heap.modules = (fun _ => none) ∧ b.heap.scripts = (fun _ => none) ∧
      Installation.test r b.heap = true := by
  intro r
  obtain ⟨a,b,found,_,_,optional⟩ := Certificate.observations p
  have cert := certificate p
  change RealmAudit.inspect (realm p) (Certificate.first (realm p)) = _ at cert
  unfold RealmAudit.inspect at cert
  rw [found,Option.map_some,Option.some.injEq] at cert
  have start := bootstrap r (Certificate.first r) empty
    (execution p 0) (free_after_errors p 0).1 {} .concurrent found
  have post := report_sound (before := empty) (fun _ => rfl) (intrinsic_injective p 0) cert
  obtain ⟨core,final,modules,scripts⟩ :=
    frame (s := Certificate.first r) (initialOwners p) (universal p) found
  exact ⟨a,b,start,post,core,final,modules.trans (by rfl'),scripts.trans (by rfl'),optional⟩

end Checks.RealmAudit
