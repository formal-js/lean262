module

public import Ecma262.Runtime.HostLayer.Exotic.Route
public import Ecma262.Runtime.Invariants
public import Ecma262.Runtime.Conformance
public import Ecma262.Runtime.EnvironmentRecords.Effects

@[expose] public section

namespace Ecma262.Runtime.HostLayer.Exotic
open Invariants

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- The methods in the first essential-internal-methods table, without
the two function-only operations or internal implementation helpers. -/
def common : Method α → Bool
  | .getProto | .setProto _ | .extensible | .prevent | .own _ | .defineOwn ..
  | .has _ | .get .. | .set .. | .delete _ | .ownKeys => true
  | .call .. | .construct .. | .isArray | .protoCycle _ => false

theorem common_all (c : Cell) (m : Method α) (yes : common m = true) :
    essential m = true ∧ hasMethod c m = true := by
  cases m <;> first | exact ⟨rfl,rfl⟩ | contradiction

def Routed (δ : Dispatch) : Prop :=
  ∀ {α : Type} (stack : ContextStack) (o : ObjectId) (c : Cell) (m : Method α),
    c.flavor = .hostExotic → δ.body stack o c m = δ.host.exoticBody stack o c m

theorem ecma (r : Realm) (opts : ScriptSyntax.Options) (host : Host) (sort : Option Sort.Policy) :
    Routed (ecmaDispatch r opts host sort) := by
  intro α stack o c m kind
  simp only [ecmaDispatch,runtimeDispatch,kind]

theorem profile (p : Conformance.Profile) (api : Option Conformance.LocaleAPI) :
    Routed (p.dispatchFor api) := by
  intro α stack o c m kind
  cases api <;> simp only [Conformance.Profile.dispatchFor,Conformance.Profile.dispatch,kind,
    ecmaDispatch,runtimeDispatch]

variable {α : Type} {δ : Dispatch} {o : ObjectId} {h final : Heap} {c : Cell} {m : Method α}
    {out : Outcome α} {sort : Option Sort.Policy} {stack : ContextStack}

theorem host_exotic (kind : c.flavor = .hostExotic) :
    family c = .host ∧ exotic c = true ∧ implementation (family c) m = .host := by
  simp [family,exotic,ordinary,kind,implementation]

theorem Routed.execution (route : Routed δ) (live : h.objects o = some c)
    (kind : c.flavor = .hostExotic) :
    Runs δ h (invoke o m) final out ↔
      ∃ body, δ.host.exoticBody h.contexts o c m = some body ∧ Runs δ h body final out := by
  rw [Conventions.method_iff]
  constructor
  · rintro ⟨u,body,found,code,run⟩
    cases live.symm.trans found
    exact ⟨body,(route _ _ _ _ kind).symm.trans code,run⟩
  · rintro ⟨body,code,run⟩
    exact ⟨c,body,live,(route _ _ _ _ kind).trans code,run⟩

/-- Only OrdinaryGetPrototypeOf, when selected, bypasses the host
algorithm among the eleven mandatory methods. -/
def ordinaryGet (host : Host) (o : ObjectId) : Method β → Bool
  | .getProto => host.ordinaryGetPrototypeOf o
  | _ => false

theorem routed_entry (valid : c.constructor = true → c.callable = true)
    (present : hasMethod c m = true) (delegated : ordinaryGet host o m = false) :
    host.exoticBody stack o c m = (host.methods stack o c m).map checked := by
  cases m <;> first | rfl | contradiction | skip
  case getProto => simp [Host.exoticBody,show host.ordinaryGetPrototypeOf o = false from delegated]
  case call => simp [Host.exoticBody,show c.callable = true from present]
  case construct =>
    have yes : c.constructor = true := present
    simp [Host.exoticBody,yes,valid yes]

theorem Routed.delegated (route : Routed δ) (live : h.objects o = some c)
    (kind : c.flavor = .hostExotic) (valid : c.constructor = true → c.callable = true)
    (present : hasMethod c m = true) (delegate : ordinaryGet δ.host o m = false) :
    Runs δ h (invoke o m) final out ↔
      (∃ body, δ.host.methods h.contexts o c m = some body ∧ Runs δ h body final out) ∧
        Host.normalOrThrow out = true := by
  rw [route.execution live kind,routed_entry valid present delegate]
  simp only [Option.map_eq_some_iff]
  constructor
  · rintro ⟨_,⟨body,found,rfl⟩,exec⟩
    obtain ⟨run,ok⟩ := checked_iff.mp exec
    exact ⟨⟨body,found,run⟩,ok⟩
  · rintro ⟨⟨body,found,run⟩,ok⟩
    exact ⟨_,⟨body,found,rfl⟩,checked_iff.mpr ⟨run,ok⟩⟩

theorem Routed.not_array (route : Routed δ) (live : h.objects o = some c)
    (kind : c.flavor = .hostExotic) :
    Runs δ h (isArray (.object o)) final result ↔ final = h ∧ result = .ok false := by
  change Runs δ h (invoke o .isArray) _ _ ↔ _
  rw [route.execution live kind]
  simp only [Host.exoticBody,Option.some.injEq]
  constructor
  · rintro ⟨_,rfl,run⟩
    cases run
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,rfl,.done⟩

theorem Routed.stop (route : Routed δ) (live : h.objects o = some c)
    (kind : c.flavor = .hostExotic) (custom : δ.host.ordinaryGetPrototypeOf o = false) :
    Runs δ h (invoke o (.protoCycle target)) final result ↔
      final = h ∧ result = .ok (decide (o = target)) := by
  rw [route.execution live kind]
  simp only [Host.exoticBody,custom,Bool.false_eq_true,ite_false,Option.some.injEq]
  constructor
  · rintro ⟨_,rfl,run⟩
    cases run
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,rfl,.done⟩

theorem Routed.follow (route : Routed δ) (live : h.objects o = some c)
    (kind : c.flavor = .hostExotic) (normal : δ.host.ordinaryGetPrototypeOf o = true) :
    (Runs δ h (invoke o .getProto) h (.ok c.base.prototype)) ∧
    (Runs δ h (invoke o (.protoCycle target)) final result ↔
      Runs δ h (protoCycle o c target) final result) := by
  rw [route.execution live kind,route.execution live kind]
  simp only [Host.exoticBody,normal,ite_true,Option.some.injEq]
  exact ⟨⟨_,rfl,.done⟩,by simp⟩

end Ecma262.Runtime.HostLayer.Exotic
