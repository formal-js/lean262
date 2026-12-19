import Ecma262.Runtime.WeakModel.Mask

namespace Checks.WeakMask
open Ecma262 Runtime WeakModel WeakProcessing
variable {δ : Dispatch} {h f : Heap} {xs : Targets} {c : Cell} {o : ObjectId} {v : Value}

/-- Calling WeakRefDeref through an arbitrary residual action cannot
expose a masked target or keep it alive. This is the direct invocation
path, with no function object or method dispatch. -/
theorem other (found : h.objects o = some c) (slot : c.weakRefTarget = some (some v))
    (selected : v ∈ xs) (uses : Value → Prop) :
    let act := Action.other (weakRefPrototypeDeref (.object o)) uses
    Runs (obliviousDispatch δ xs) h (act.program xs) f result ↔
      f = h ∧ result = .ok .undefined := by
  simp [Action.program,direct,Query.dereference,found,Query.refResult,slot,selected,eq_comm]

/-- The continuation must see undefined, even if it throws it instead
of returning it. -/
theorem throws (found : h.objects o = some c) (slot : c.weakRefTarget = some (some v))
    (selected : v ∈ xs) :
    Runs (obliviousDispatch δ xs) h (Program.bind (weakRefPrototypeDeref (.object o))
      (fun w => (Program.fail (.thrown w) : Program Value))) f result ↔
        f = h ∧ result = .error (.thrown .undefined) := by
  rw [direct_bind found slot selected]
  exact EnvironmentRecords.finish_iff

/-- A new WeakRef's AddToKeptObjects is independent of WeakRefDeref.
Even a selected target must be kept by an explicit addition. -/
theorem added (δ : Dispatch) (v : Value) (xs : Targets) (h : Heap) :
    Runs (obliviousDispatch δ xs) h (addToKeptObjects v)
      {h with keptAlive := h.keptAlive ++ [v]} (.ok ()) :=
  .step .keepAlive .done

theorem ordinary {initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} :
    Runs (ecmaDispatch initial opts host policy) h (weakRefDeref (some v)) f result ↔
      f = {h with keptAlive := h.keptAlive ++ [v]} ∧ result = .ok v :=
  target_iff

end Checks.WeakMask
