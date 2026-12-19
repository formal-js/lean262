import Ecma262.Runtime.RealmAudit.Index
import Ecma262.Runtime.Installation.Optional
import Checks.RealmLayout

namespace Checks.RealmAudit.Certificate
open Ecma262 Ecma262.Runtime Ecma262.Runtime.RealmLayout Ecma262.Runtime.RealmStages
open Ecma262.Runtime.RealmAudit Checks.RealmLayout

set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

def first (r : Realm) : State :=
  fromErrors r (after empty (wellKnownSymbols r)) 1000

/-- Observe the allocator at both checkpoints and test the optional
properties on the final heap during the same indexed evaluation. -/
def positions (r : Realm) (s : State) : Option (Nat × Nat × Bool) :=
  ((Index.plan r).run (Index.start s)).bind fun (_,a) =>
    ((Index.globalPlan r).run a).map fun (_,b) =>
      (a.next,b.next,Installation.test r (Index.state b).heap)

theorem positions_eq (r : Realm) (s : State) :
    positions r s = (checkpoints r s {} .concurrent).map
      (fun (a,b) => (a.next,b.next,Installation.test r b.heap)) := by
  have core := (Index.plan r).agree (Index.start s)
  rw [Index.start_eq] at core
  unfold positions checkpoints runRest
  rw [← core]
  cases (Index.plan r).run (Index.start s) with
  | none => rfl
  | some pair =>
    obtain ⟨_,a⟩ := pair
    simp only [Option.map_some,Index.unpack,Option.bind_eq_bind,Option.bind_some]
    rw [← (Index.globalPlan r).agree]
    cases (Index.globalPlan r).run a <;> rfl

/-- Earlier snapshots occur before installing the remainder of the
standard objects. Their optional switches can also be set independently
of the host browser setting. -/
def tables (r : Realm) (s : State) (legacy : Bool) : Option (Nat × Nat × Bool) :=
  (Index.execAll r (Index.start s) (throughWeak r legacy legacy true)).bind fun t =>
    ((Index.collectionsPlan r).run t).map fun (_,u) =>
      (t.next,u.next,aliases r (Index.state u).heap)

theorem tables_eq (r : Realm) (s : State) (legacy : Bool) :
    tables r s legacy = RealmStages.inspect r s legacy legacy true := by
  have early := Index.execAll_eq r (Index.start s) (throughWeak r legacy legacy true)
  rw [Index.start_eq] at early
  unfold tables RealmStages.inspect
  rw [← early]
  cases Index.execAll r (Index.start s) (throughWeak r legacy legacy true) with
  | none => rfl
  | some t =>
    simp only [Option.map_some,Option.bind_some]
    rw [← (Index.collectionsPlan r).agree]
    cases (Index.collectionsPlan r).run t <;> rfl

def endpoint (mode : Bool) : Nat := if mode then 1494 else 1471

def complete (mode : Bool) (p : Policies) : Bool :=
  let r := realm {p with browser := mode}
  let s := first r
  Index.verifyDefault r s &&
    decide (positions r s = some (endpoint mode,endpoint mode,true))

def intermediate (legacy : Bool) (p : Policies) : Bool :=
  let r := realm p
  decide (tables r (first r) legacy =
    some (if legacy then 1118 else 1112,if legacy then 1163 else 1157,true))

/- The default initializer stores its host policies, but never calls the
locale, power, or implementation-approximated math facilities. Supply
closed, interval-admissible test data for the two executable checks.
These checks only test the Boolean part of the report. They neither
assume nor prove the owner and environment equalities in the certificate. -/

private def probe (browser : Bool) : Policies where
  browser := browser
  web := ⟨false,fun _ => false⟩
  roundUp := fun _ _ => false
  localeFormatPolicy := {date := fun _ _ => JSString.empty}
  mathPolicy := ⟨fun _ _ _ => Number.zero,fun a _ _ => Ecma262.Runtime.MathInput.zero_allowed a⟩
  power := fun _ _ => Number.zero

#guard (RealmAudit.inspect (realm (probe false)) (first (realm (probe false)))).any Report.passed
#guard (RealmAudit.inspect (realm (probe true)) (first (realm (probe true)))).any Report.passed

/- The kernel evaluates a closed expression. Choose a counterexample
policy if one exists. The fallback only makes the choice total. Neither
that choice nor the host functions inside it reduce during the proofs.
A successful kernel check therefore excludes every counterexample. -/
open Classical in
noncomputable def representative (test : Policies → Bool) : Policies :=
  if bad : ∃ p, test p ≠ true then bad.choose else probe false

theorem all_policies {test : Policies → Bool}
    (ok : test (representative test) = true) (p : Policies) : test p = true := by
  apply Classical.byContradiction
  intro fails
  have bad : ∃ q, test q ≠ true := ⟨p,fails⟩
  unfold representative at ok
  rw [dite_eq_left bad] at ok
  exact bad.choose_spec ok

-- Check the modes sequentially to bound peak memory.
set_option maxHeartbeats 80000000
set_option Elab.async false in
private theorem early (legacy : Bool) (p : Policies) : intermediate legacy p = true := by
  apply all_policies
  cases legacy <;>
    simp only [intermediate,tables,throughWeak,throughGenerators,sorted_rows,
      weakSteps,weakConstructorPresent,Bool.or_true] <;> decide +kernel

set_option Elab.async false in
private theorem standard : complete false (representative (complete false)) = true := by
  simp only [complete,positions,Index.verifyDefault,Index.plan_run,throughWeak,
    throughGenerators,sorted_rows]
  decide +kernel

set_option Elab.async false in
private theorem browser : complete true (representative (complete true)) = true := by
  simp only [complete,positions,Index.verifyDefault,Index.plan_run,throughWeak,
    throughGenerators,sorted_rows]
  decide +kernel

theorem valid (p : Policies) :
    let r := realm p
    Index.verifyDefault r (first r) = true ∧
    (checkpoints r (first r) {} .concurrent).map
      (fun (a,b) => (a.next,b.next,Installation.test r b.heap)) =
      some (endpoint p.browser,endpoint p.browser,true) := by
  have all (mode : Bool) : complete mode p = true := by
    cases mode
    · exact all_policies standard p
    · exact all_policies browser p
  have h := all p.browser
  simp only [complete,Bool.and_eq_true_iff,decide_eq_true_eq,positions_eq] at h
  exact h

theorem observations (p : Policies) :
    let r := realm p
    ∃ a b, checkpoints r (first r) {} .concurrent = some (a,b) ∧
      a.next = endpoint p.browser ∧ b.next = endpoint p.browser ∧
      Installation.test r b.heap = true := by
  obtain ⟨⟨a,b⟩,found,eq⟩ := Option.map_eq_some_iff.mp (valid p).2
  simp only [Prod.mk.injEq] at eq
  exact ⟨a,b,found,eq⟩

theorem sizes (p : Policies) :
    let r := realm p
    (checkpoints r (first r) {} .concurrent).map (fun (a,b) => (a.next,b.next)) =
      some (endpoint p.browser,endpoint p.browser) := by
  intro r
  obtain ⟨a,b,found,one,two,_⟩ := observations p
  simp only [r,found,Option.map_some,one,two]

theorem address (p : Policies) (legacy : Bool) :
    let r := realm p
    RealmStages.inspect r (first r) legacy legacy true =
      some (if legacy then 1118 else 1112,if legacy then 1163 else 1157,true) := by
  intro r
  rw [← tables_eq]
  exact of_decide_eq_true (early legacy p)

end Checks.RealmAudit.Certificate
