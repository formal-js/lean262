import Ecma262.Runtime.Tail.Resources.ScriptBranchFresh
import Ecma262.Runtime.Tail.Resources.ScriptBranchScope
import Checks.RealmAudit

namespace Checks.ScriptBranch
open Ecma262 Runtime Runtime.Tail.Resources Runtime.Tail.Resources.ScriptBranch
open Runtime.RealmAudit Runtime.RealmStages Runtime.RealmLayout
open Checks.RealmLayout Checks.RealmAudit
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048
set_option maxHeartbeats 32000000

def available (c : Cell) : Bool :=
  match c.flavor with
  | .ordinary => c.typedArray.isNone && (c.base.own (.str Branch.keyF)).isNone
  | _ => false

def nextMethod (c : Cell) : Bool :=
  match c.flavor with
  | .builtin (.generatorMethod false .next) => c.callable
  | _ => false

def properties (r : Realm) (h : Heap) :=
  h.contexts.length == 1 && (h.objects r.globalObject).any available &&
    (h.objects r.generatorNext).any nextMethod

def inspect (r : Realm) (s : RealmStages.State) : Option Bool :=
  ((Index.plan r).run (Index.start s)).bind fun (_,a) =>
    ((Index.globalPlan r).run a).map fun (_,b) => properties r (Index.state b).heap

theorem correspondence (r : Realm) (s : RealmStages.State) :
    inspect r s = (checkpoints r s {} .concurrent).map (fun (_,b) => properties r b.heap) := by
  have core := (Index.plan r).agree (Index.start s)
  rw [Index.start_eq] at core
  unfold inspect checkpoints runRest
  rw [← core]
  cases (Index.plan r).run (Index.start s) with
  | none => rfl
  | some pair =>
    obtain ⟨_,a⟩ := pair
    simp only [Option.map_some,Index.unpack,Option.bind_eq_bind,Option.bind_some]
    rw [← (Index.globalPlan r).agree]
    cases (Index.globalPlan r).run a <;> rfl

def test (p : Policies) : Bool :=
  let r := realm {p with browser := false}
  decide (inspect r (Certificate.first r) = some true)

set_option Elab.async false in
theorem verified : test (Certificate.representative test) = true := by
  simp only [test,inspect,Index.plan_run,throughWeak,throughGenerators,sorted_rows]
  decide +kernel

theorem sound {r : Realm} {h : Heap} (owned : Index.AllOwned r h)
    (ok : properties r h = true) :
    h.contexts.length = 1 ∧ OpenName r h ∧ Branch.Next r h := by
  simp only [properties,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨stack,obj⟩,gen⟩ := ok
  refine ⟨stack,?_,?_⟩
  · cases e : h.objects r.globalObject with
    | none => simp [e] at obj
    | some c =>
      refine ⟨c,e,?_⟩
      rw [e,Option.any_some] at obj
      unfold available at obj
      split at obj <;> try contradiction
      exact ⟨by assumption,by simpa only [Bool.and_eq_true,Option.isNone_iff_eq_none] using obj⟩
  · cases e : h.objects r.generatorNext with
    | none => simp [e] at gen
    | some c =>
      rw [e,Option.any_some] at gen
      unfold nextMethod at gen
      split at gen <;> try contradiction
      exact ⟨c,e,by assumption,owned _ _ e gen,gen⟩

/-- A complete ordinary host-defined realm initialization from the empty
store. Its current execution context and the actual installed global object
and generator-next method prepare the starting state of the script. -/
theorem bootstrap (p : Policies) (off : p.browser = false) :
    let r := realm p
    ∃ a b k, Bootstrapped r empty {} .concurrent a b ∧
      b.heap.contexts.length = 1 ∧ OpenName r b.heap ∧ Branch.Next r b.heap ∧
      b.heap.envs r.globalEnv = some (.global (emptyGlobal r)) ∧
      Lexical.Room b.heap k ∧ b.heap.scripts k = none := by
  intro r
  obtain ⟨a,b,found,_,_,_⟩ := Certificate.observations p
  have passed := Certificate.all_policies verified p
  simp only [test,←off,decide_eq_true_eq] at passed
  change inspect r (Certificate.first r) = some true at passed
  rw [correspondence,found,Option.map_some,Option.some.injEq] at passed
  have cert := certificate p
  change Runtime.RealmAudit.inspect r (Certificate.first r) = _ at cert
  unfold Runtime.RealmAudit.inspect at cert
  rw [found,Option.map_some,Option.some.injEq] at cert
  have start := RealmStages.bootstrap r (Certificate.first r) empty
    (Checks.RealmStages.execution p 0) (Checks.RealmStages.free_after_errors p 0).1 {} .concurrent found
  have post := report_sound (before := empty) (fun _ => rfl) (intrinsic_injective p 0) cert
  have owner := (frame (s := Certificate.first r) (initialOwners p) (universal p) found).2.1
  obtain ⟨length,openName,next⟩ := sound owner passed
  obtain ⟨k,room,fresh⟩ := space_after start.run (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) start.free
  exact ⟨a,b,k,start,length,openName,next,post.globalBindings.2.1,room,fresh⟩

end Checks.ScriptBranch
