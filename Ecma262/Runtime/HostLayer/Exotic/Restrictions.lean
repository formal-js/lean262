module

public import Ecma262.Runtime.HostLayer.Exotic.Tables

@[expose] public section

namespace Ecma262.Runtime.HostLayer.Exotic
open Invariants

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {α : Type} {r : Realm} {opts : ScriptSyntax.Options} {δ : Dispatch}
    {start h final : Heap} {trace : List Invocation} {o : ObjectId} {c : Cell}
    {m : Method α} {body : Program α} {x : α}
    {additional : Invocation → Prop} {revocable : ObjectId → Prop}
    {unsupported : Heap → ObjectId → {α : Type} → Method α → Prop}

/-- Optional extensions must preserve the behavior of these methods
even when the dispatch itself is supplied by another implementation. -/
theorem installed {p : Conformance.Profile} {api ext}
    (ok : Conformance.Installation p ext δ api start h)
    (live : h.objects o = some c) (kind : c.flavor = .hostExotic)
    (valid : c.constructor = true → c.callable = true)
    (has : hasMethod c m = true) (custom : ordinaryGet p.host o m = false) :
    Runs δ h (invoke o m) final out ↔
      (∃ impl, p.host.methods h.contexts o c m = some impl ∧ Runs δ h impl final out) ∧
      Host.normalOrThrow out = true := by
  have owned : (p.dispatchFor api).host = p.host := by cases api <;> rfl
  have equiv := Routed.delegated (profile p api) (out := out) (final := final)
    live kind valid has (owned.symm ▸ custom)
  rw [owned] at equiv
  have equivRun (action : Program α) := ok.behavior α action h final out
  simp only [equivRun]
  exact equiv

theorem append_step (pre : Trace r δ additional start trace h) {event : Observation}
    (next : realized r δ ⟨h,final,event⟩ ∨ additional ⟨h,final,event⟩) :
    Trace r δ additional start (trace ++ [⟨h,final,event⟩]) final := by
  induction pre with
  | nil => exact .cons next .nil
  | cons first _ ih => exact .cons first (ih next)

/-- Constraints on the actual unwrapped host algorithm, not just
observations that a separate interface chooses to report. The prefix
may include arbitrary additional interfaces. Only calls from the
method table's input domain are used. -/
theorem constrained (route : Routed δ)
    (laws : ObjectBehaviors r opts δ start additional revocable unsupported)
    (pre : Trace r δ additional start trace h)
    (live : h.objects o = some c) (kind : c.flavor = .hostExotic)
    (has : hasMethod c m = true) (domain : wellTyped h m)
    (custom : ordinaryGet δ.host o m = false)
    (code : δ.host.methods h.contexts o c m = some body) (done : Runs δ h body final (.ok x)) :
    let ledger := (trace.map Invocation.event).foldl advance initial
    accepts ledger (normal o m x) = true ∧ normalResult final m x ∧
      ((ledger o).closed = true → closedResult δ h final o m x) := by
  have table := (laws.tables _ _ pre _ _ live).1
  have run := (route.delegated live kind table.constructorCalls has custom).mpr
    ⟨⟨body,code,done⟩,rfl⟩
  have ess : essential m = true := by cases m <;> first | rfl | contradiction
  have step : realized r δ ⟨h,final,normal o m x⟩ :=
    ⟨⟨ess,⟨c,live,has⟩,run.expose_normal _⟩,domain⟩
  have valid := (laws.essential _ _ (append_step pre (.inl step))).1
  obtain ⟨check,edge,_⟩ := ((respects_append ..).mp valid).2
  rw [List.map_cons,checkFrom,Bool.and_eq_true] at check
  exact ⟨check.1,edge.2⟩

theorem keys (route : Routed δ)
    (laws : ObjectBehaviors r opts δ start additional revocable unsupported)
    (pre : Trace r δ additional start trace h)
    (live : h.objects o = some c) (kind : c.flavor = .hostExotic)
    {handler : Program (List Key)}
    (code : δ.host.methods h.contexts o c .ownKeys = some handler)
    (done : Runs δ h handler final (.ok ks)) :
    ks.Nodup ∧ ((((trace.map Invocation.event).foldl advance initial) o).closed = true →
      ∀ k, k ∈ ks ↔ observableOwn δ final o k) := by
  obtain ⟨accept,_,closed⟩ :=
    constrained route laws pre live kind (m := .ownKeys) rfl True.intro rfl code done
  simp only [accepts,normal,History.accepts,History.normalOK,Bool.and_eq_true,decide_eq_true_eq] at accept
  exact ⟨accept.2.1.1,closed⟩

theorem getter_setter (route : Routed δ)
    (laws : ObjectBehaviors r opts δ start additional revocable unsupported)
    (pre : Trace r δ additional start trace h)
    (live : h.objects o = some c) (kind : c.flavor = .hostExotic)
    {handler : Program (Option Property)}
    (code : δ.host.methods h.contexts o c (.own k) = some handler)
    (done : Runs δ h handler final (.ok (some ⟨.accessor g s,e,conf⟩))) :
    callable final g ∧ callable final s :=
  (constrained route laws pre live kind (m := .own k) rfl True.intro rfl code done).2.1

end Ecma262.Runtime.HostLayer.Exotic
