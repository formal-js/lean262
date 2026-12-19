module

public import Ecma262.Runtime.HostLayer.Exotic.Tables

@[expose] public section

namespace Ecma262.Runtime.HostLayer.Exotic.ReadOnly
open Invariants

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- An example host, not an ECMAScript intrinsic. It provides a
read-only view indexed by the target and the requested key. The values
are virtual, not reported as own descriptors. Like extensible typed
arrays that reject PreventExtensions, the view makes no permanent
non-extensibility promise. If callable it echoes the receiver. If
constructible it returns the existing object. -/
abbrev Lookup := ObjectId → Key → Option Value

def answer (lookup : Lookup) (o : ObjectId) : Method α → α
  | .getProto => none
  | .setProto p => p.isNone
  | .extensible => true
  | .prevent => false
  | .own _ => none
  | .defineOwn .. => false
  | .has k => (lookup o k).isSome
  | .get k _ => (lookup o k).getD .undefined
  | .set .. => false
  | .delete _ => true
  | .ownKeys => []
  | .call recv _ => recv
  | .construct .. => o
  | .isArray => false
  | .protoCycle t => decide (o = t)

def host (lookup : Lookup) : Host where
  methods := fun _ o _ m => some (.done (answer lookup o m))

def Region (h : Heap) : Prop :=
  ∀ o c, h.objects o = some c →
    c.flavor = .hostExotic ∧ (c.constructor = true → c.callable = true)

variable {α : Type} {lookup : Lookup} {δ : Dispatch} {r : Realm}
    {o : ObjectId} {h final : Heap} {c : Cell} {m : Method α} {out : Outcome α}
    {trace : List Invocation}

theorem entry (route : Routed δ) (fixed : δ.host = host lookup) (region : Region h)
    (live : h.objects o = some c) (offered : hasMethod c m = true) :
    δ.body h.contexts o c m = some (.done (answer lookup o m)) := by
  obtain ⟨kind,valid⟩ := region _ _ live
  have raw : ordinaryGet (host lookup) o m = false := by cases m <;> rfl
  rw [route _ _ _ _ kind,fixed,routed_entry valid offered raw]
  rfl

theorem runs (route : Routed δ) (fixed : δ.host = host lookup) (region : Region h)
    (live : h.objects o = some c) (offered : hasMethod c m = true) :
    Runs δ h (invoke o m) final out ↔ final = h ∧ out = .ok (answer lookup o m) := by
  have code := entry route fixed region live offered
  rw [Conventions.method_iff]
  constructor
  · rintro ⟨u,_,found,method,run⟩
    cases live.symm.trans found
    cases code.symm.trans method
    cases run
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,_,live,code,.done⟩

theorem exposed (route : Routed δ) (fixed : δ.host = host lookup) (region : Region h)
    (live : h.objects o = some c) (offered : hasMethod c m = true)
    (run : Runs δ h (exposeThrow r (invoke o m)) final out) :
    final = h ∧ out = .ok (answer lookup o m) := by
  unfold exposeThrow at run
  obtain ⟨_,_,captured,rest⟩ := Conventions.steps_iff.mp run
  obtain ⟨_,rfl,action⟩ := JobCallback.uncapture captured
  obtain ⟨rfl,rfl⟩ := (runs route fixed region live offered).mp action
  cases rest
  exact ⟨rfl,rfl⟩

theorem no_history (lookup : Lookup) (o : ObjectId) (m : Method α) :
    advance initial (normal o m (answer lookup o m)) = initial := by
  have learned : History.learn {} m (answer lookup o m) = {} := by cases m <;> rfl
  funext target
  simp [advance,initial,normal,learned]

theorem event (route : Routed δ) (fixed : δ.host = host lookup) {step : Invocation}
    (region : Region step.before) (run : realized r δ step) :
    step.after = step.before ∧ advance initial step.event = initial ∧
    accepts initial step.event = true ∧ boundary δ initial step := by
  obtain ⟨before,after,ev⟩ := step
  cases ev with
  | answer target op result =>
    obtain ⟨ess,⟨u,live,offered⟩,action⟩ := run.1
    have check : after = before ∧ result = .ok (answer lookup target op) :=
      exposed route fixed region live offered action
    obtain ⟨rfl,rfl⟩ := check
    refine ⟨rfl,no_history lookup target op,?_,⟨_,live,offered,(region _ _ live).2⟩,?_,?_⟩
    · cases op <;> first | rfl | contradiction | skip
      case setProto p => cases p <;> rfl
    · cases op <;> exact True.intro
    · intro closed
      contradiction

theorem histories (route : Routed δ) (fixed : δ.host = host lookup) (region : Region h)
    (run : Trace r δ (fun _ => False) h trace final) :
    final = h ∧ respects δ initial trace ∧ persistentAbsence δ initial trace ∧
      ∀ step ∈ trace, step.after = step.before ∧ Region step.before := by
  induction run with
  | nil => exact ⟨rfl,⟨rfl,True.intro⟩,True.intro,by simp⟩
  | @cons first tail _ run _ ih =>
    obtain ⟨same,unchanged,ok,valid⟩ := event route fixed region (run.resolve_right id)
    obtain ⟨done,⟨check,obs⟩,missing,keeps⟩ := ih (same.symm ▸ region)
    refine ⟨done.trans same,⟨?_,?_⟩,?_,?_⟩
    · rw [List.map_cons,checkFrom,unchanged,ok,check]
      rfl
    · rw [obligations,unchanged]
      exact ⟨valid,obs⟩
    · rw [persistentAbsence,unchanged]
      exact ⟨fun _ _ closed => by contradiction,missing⟩
    · intro step mem
      rcases List.mem_cons.mp mem with rfl|later
      · exact ⟨same,region⟩
      · exact keeps _ later

/-- Every finite observation history of this host is legal, not just
calls on one target, and every declared method is supplied. -/
theorem behavior (route : Routed δ) (fixed : δ.host = host lookup) (region : Region h)
    (r : Realm) (opts : ScriptSyntax.Options) :
    ObjectBehaviors r opts δ h (fun _ => False) (fun _ => False) (fun _ _ {_} _ => False) := by
  constructor
  · intro trace final run
    obtain ⟨_,ok,missing,_⟩ := histories route fixed region run
    exact ⟨ok,missing⟩
  · intro trace final run o c found
    have same := (histories route fixed region run).1
    subst final
    obtain ⟨kind,valid⟩ := region _ _ found
    refine ⟨(route.table_iff kind).mpr ⟨found,valid,?_,fun _ _ bad => False.elim bad⟩,?_⟩
    · intro β op _ _
      rw [fixed]
      exact ⟨_,rfl⟩
    · simp [exoticSlots,kind]
  · intro trace final run step mem
    obtain ⟨same,inside⟩ := (histories route fixed region run).2.2.2 _ mem
    rw [same]
    refine ⟨fun o c live _ => ⟨c,live,rfl,Preserves.refl _⟩,?_⟩
    intro o c live _
    refine ⟨c,live,rfl,?_⟩
    rw [(inside _ _ live).1]
    exact True.intro

end Ecma262.Runtime.HostLayer.Exotic.ReadOnly
