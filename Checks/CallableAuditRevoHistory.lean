import Checks.CallableAuditRevo

namespace Checks.CallableAuditRevo
open Ecma262 Ecma262.Runtime Runtime.Invariants Runtime.InvariantAudit
open Runtime.CallableAudit Runtime.CallableAudit.Revocation Runtime.CallableAudit.Traps
open Checks.CallableAuditHistory (target getterId keyA)
open Checks.CallableAudit (keyC)
open Checks.CallableAuditProxy (proxy handler frozen)
set_option maxHeartbeats 2600000
set_option maxRecDepth 16384

def earlier (r : Realm) : List Invocation :=
  let h := start r true
  [⟨h,h,normal proxy .extensible false⟩,⟨h,h,normal proxy (.own keyA) (some frozen)⟩,
    ⟨h,h,normal proxy (.own keyC) (some (propertyC true))⟩]

theorem prior (caller r : Realm) :
    Trace caller (ecmaDispatch caller) (fun _ => False) (start r true) (earlier r) (start r true) := by
  refine .cons (step := ⟨_,_,normal proxy .extensible false⟩)
    (.inl (Checks.CallableAuditProxy.observe (link r true) .extensible (fun _ ans => ans.2))) ?_
  refine .cons (step := ⟨_,_,normal proxy (.own keyA) (some frozen)⟩)
    (.inl (Checks.CallableAuditProxy.observe (link r true) (.own _) (fun _ ans => ans.2))) ?_
  refine .cons (step := ⟨_,_,normal proxy (.own keyC) (some (propertyC true))⟩)
    (.inl (Checks.CallableAuditProxy.observe (link r true) (.own _) (fun _ ans => ans.2))) .nil

def query := Attempt.delete keyA
def raced (caller r : Realm) :=
  (successful r query).set ⟨6⟩ (errorCell (caller.errorProto (.native .typeError)))
def event (caller r : Realm) :=
  Switch (start r true) (raced caller r) proxy query (.error (.thrown (.object ⟨6⟩)))

theorem during (caller r : Realm) : realized caller (ecmaDispatch caller) (event caller r) := by
  have raw : Runs (ecmaDispatch caller) (start r true) (invoke proxy (.delete keyA))
      (successful r query) (.error (.fault .typeError)) := response caller r query
  exact ⟨⟨rfl,⟨_,(link r true).active.live.choose_spec.1,rfl⟩,
    Runs.expose_fault caller raw (o := ⟨6⟩) rfl⟩,True.intro⟩

def final (caller r : Realm) :=
  (raced caller r).set ⟨7⟩ (errorCell (caller.errorProto (.native .typeError)))
def next (caller r : Realm) : Invocation :=
  ⟨raced caller r, final caller r, thrown proxy (.own keyC) (.object ⟨7⟩)⟩

theorem after (caller r : Realm) : realized caller (ecmaDispatch caller) (next caller r) := by
  obtain ⟨eff,_⟩ := delivered (route caller r true query) (link r true).found (kind r true) (during caller r)
  obtain ⟨obj,hit,_⟩ := eff.dead.proxy
  exact ⟨⟨rfl,⟨_,hit,rfl⟩,(eff.dead.observe (r := caller) (opts:={}) (host:={})
    (policy:=none) (.own keyC) rfl).mpr ⟨⟨7⟩,rfl,rfl,rfl⟩⟩,True.intro⟩

/-- A closed proxy reports one frozen key and one configurable key. Its
deletion trap revokes it, erases the configurable key and incorrectly
reports success for the frozen key. Two distinct TypeErrors are allocated,
first for the invalid answer and then for a new query of the revoked proxy. -/
theorem history (caller r : Realm) :
    let whole := earlier r ++ [event caller r, next caller r]
    Trace caller (ecmaDispatch caller) (fun _ => False) (start r true) whole (final caller r) ∧
    Verified (ecmaDispatch caller) initial whole ∧ Dead (final caller r) proxy getterId ∧
    (final caller r).objects target = some (removed r) ∧
    (final caller r).objects ⟨6⟩ = some (errorCell (caller.errorProto (.native .typeError))) ∧
    (final caller r).objects ⟨7⟩ = some (errorCell (caller.errorProto (.native .typeError))) := by
  have inputs : ∀ item ∈ earlier r, Traps.Input {} (start r true) proxy handler item.event := by
    intro item mem
    simp only [earlier,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact .query .extensible
    · exact .query (.own _)
    exact .query (.own _)
  obtain ⟨run,ok,_,denied,_⟩ := across (revocable := (· = proxy)) (prior caller r)
    (link _ _) inputs (route caller r true query) (during caller r) (tail := [next caller r])
    (.cons (step := next caller r) (.inl (after caller r)) .nil)
    (by intro item mem; have eq := List.mem_singleton.mp mem;subst item;rfl) rfl
  exact ⟨run,ok,denied.1,rfl,rfl,rfl⟩

end Checks.CallableAuditRevo
