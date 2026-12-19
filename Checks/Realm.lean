import Ecma262.Runtime.Intrinsics

namespace Checks.Realm
open Ecma262 Ecma262.Runtime
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

theorem distinct_names : (Intrinsic.all.map Intrinsic.name).Nodup := by decide +kernel
theorem distinct_globals : Intrinsic.globals.Nodup := by decide +kernel

theorem global_functions (r : Runtime.Realm) :
    Intrinsic.functions.map (Intrinsic.binding r) =
      (lit "eval",r.evalFunction) ::
      (globalFunctions false).map (fun (name,_,op) => (name,r.globalFunction op)) := by rfl

theorem intrinsic_counts :
    Intrinsic.all.length = 75 ∧ Intrinsic.globals.length = 58 ∧
    Intrinsic.constructors.length = 45 := by decide

theorem unexposed : Intrinsic.AsyncFunction.globalName = none ∧
    Intrinsic.TypedArray.globalName = none ∧ Intrinsic.ThrowTypeError.globalName = none :=
  ⟨rfl,rfl,rfl⟩

theorem ordinary_global (r : Runtime.Realm) :
    validGlobal (ordinaryWithSlots (some r.objectProto) []) = true := rfl

theorem no_callable_global (c : Cell) (valid : validGlobal c = true) :
    c.callable = false ∧ c.constructor = false := by
  simp only [validGlobal,Bool.and_eq_true,Bool.not_eq_true'] at valid
  exact valid.1

theorem register (δ : Dispatch) (h : Heap) (r : Runtime.Realm) (fresh : h.realms r.identity = none)
    (owner : r.agentSignifier = δ.host.agentSignifier) :
    ∃ h', Executes δ h (.registerRealm r) h' (.ok ()) ∧
      h'.realms r.identity = some r ∧
      (∀ site, h'.templates r.identity site = none) ∧
      h'.importHistory (.realm r.identity) = {} ∧
      h'.randomCounts r.identity = 0 ∧
      ∀ other, other ≠ r.identity → h'.realms other = h.realms other ∧
        h'.templates other = h.templates other ∧
        h'.importHistory (.realm other) = h.importHistory (.realm other) := by
  refine ⟨_,.registerRealm fresh owner,?_⟩
  simp
  intro other ne
  simp [ne]

end Checks.Realm
