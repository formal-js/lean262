module

public import Ecma262.Runtime.HostLayer.Exotic.Routing

@[expose] public section

namespace Ecma262.Runtime.HostLayer.Exotic
open Invariants
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {α : Type} {δ : Dispatch} {o : ObjectId} {h final : Heap} {c : Cell} {m : Method α}
    {r : Realm} {opts : ScriptSyntax.Options} {unsupported : {α : Type} → Method α → Prop}

/-- Supplying an algorithm is distinct from supporting every use.
In particular a host may not mark a missing table entry unsupported
and rely on the absence of a derivation as if it were TypeError. -/
def Complete (host : Host) (stack : ContextStack) (o : ObjectId) (c : Cell) :=
  ∀ {β : Type} (op : Method β), hasMethod c op = true → ordinaryGet host o op = false →
    ∃ body, host.methods stack o c op = some body

theorem Routed.table_iff (route : Routed δ) (kind : c.flavor = .hostExotic) :
    MethodTable r opts δ h o c unsupported ↔
      h.objects o = some c ∧ (c.constructor = true → c.callable = true) ∧
      Complete δ.host h.contexts o c ∧
      ∀ {β : Type} (op : Method β), hasMethod c op = true → unsupported op →
        unsupportedExoticUse δ h o op := by
  constructor
  · intro table
    refine ⟨table.live,table.constructorCalls,?_,?_⟩
    · intro β op has custom
      obtain ⟨body,defined,_⟩ := table.present op has
      rw [route _ _ _ _ kind,routed_entry table.constructorCalls has custom] at defined
      obtain ⟨raw,code,_⟩ := Option.map_eq_some_iff.mp defined
      exact ⟨raw,code⟩
    · intro β op has bad
      obtain ⟨_,_,require,_⟩ := table.present op has
      exact require bad
  · rintro ⟨live,valid,complete,reject⟩
    refine ⟨live,valid,?_⟩
    intro β op has
    have present : ∃ body, δ.host.exoticBody h.contexts o c op = some body := by
      cases delegated : ordinaryGet δ.host o op with
      | false =>
        obtain ⟨raw,code⟩ := complete op has delegated
        rw [routed_entry valid has delegated,code]
        exact ⟨_,rfl⟩
      | true =>
        cases op <;> try contradiction
        have fixed : δ.host.ordinaryGetPrototypeOf o = true := delegated
        simp [Host.exoticBody,fixed]
    obtain ⟨body,code⟩ := present
    refine ⟨body,(route _ _ _ _ kind).trans code,reject op has,?_⟩
    intro _
    simp only [prescribed,family,kind,implementation]
    exact ⟨body,code,fun _ _ => Iff.rfl⟩

/-- For every essential operation, including the two additional
function methods, dispatch has an entry exactly when the object
supports the method. No claim about termination is implicit here. -/
theorem Routed.present_iff (route : Routed δ) (kind : c.flavor = .hostExotic)
    (table : MethodTable r opts δ h o c unsupported) (ess : essential m = true) :
    (∃ body, δ.body h.contexts o c m = some body) ↔ hasMethod c m = true := by
  constructor
  · rintro ⟨body,code⟩
    rw [route _ _ _ _ kind] at code
    cases m <;> first | exact rfl | contradiction | skip
    case call =>
      apply Classical.byContradiction
      intro bad
      change ¬ c.callable = true at bad
      simp [Host.exoticBody,bad] at code
    case construct =>
      apply Classical.byContradiction
      intro bad
      change ¬ c.constructor = true at bad
      simp [Host.exoticBody,bad] at code
  · intro has
    obtain ⟨body,code,_⟩ := table.present m has
    exact ⟨body,code⟩

theorem Routed.every (route : Routed δ) (kind : c.flavor = .hostExotic)
    (table : MethodTable r opts δ h o c unsupported) (yes : common m = true) :
    ∃ body, δ.body h.contexts o c m = some body :=
  (route.present_iff kind table (common_all c m yes).1).mpr (common_all c m yes).2

theorem Routed.function_methods (route : Routed δ) (kind : c.flavor = .hostExotic)
    (table : MethodTable r opts δ h o c unsupported) (recv : Value) (args : List Value)
    (target : ObjectId) :
    ((∃ body, δ.body h.contexts o c (.call recv args) = some body) ↔ c.callable = true) ∧
    ((∃ body, δ.body h.contexts o c (.construct args target) = some body) ↔
        c.constructor = true) ∧ (c.constructor = true → c.callable = true) :=
  ⟨route.present_iff kind table (m := .call recv args) rfl,
   route.present_iff kind table (m := .construct args target) rfl,table.constructorCalls⟩

theorem no_call (live : h.objects o = some c)
    (absent : c.callable = false) :
    Runs δ h (call (.object o) recv args) final out ↔ final = h ∧ out = .error (.fault .typeError) := by
  constructor
  · intro run
    cases run with
    | step cmd next =>
      obtain ⟨_,found,rfl,rfl⟩ := EnvironmentRecords.evidence cmd
      cases live.symm.trans found
      simp only [bind,Program.bind,absent,Bool.false_eq_true,ite_false,Program.raise,Program.fail] at next
      cases next
      exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    refine .step (.read live) ?_
    simp only [bind,Program.bind,absent,Bool.false_eq_true,ite_false,Program.raise,Program.fail]
    exact .done

theorem Routed.no_construct (route : Routed δ) (live : h.objects o = some c)
    (kind : c.flavor = .hostExotic) (absent : c.constructor = false) :
    ¬Runs δ h (construct o args target) final out := by
  unfold construct
  rw [route.execution live kind]
  simp [Host.exoticBody,absent]

end Ecma262.Runtime.HostLayer.Exotic
