import Ecma262.Runtime.NativeErrors
import Checks.RealmAudit

namespace Checks.NativeErrors
open Ecma262 Ecma262.Runtime Ecma262.Runtime.NativeErrors Ecma262.Runtime.RealmLayout
open Ecma262.Runtime.RealmStages Ecma262.Runtime.RealmAudit
open Checks.RealmStages (registered populatedErrors execution free_after_errors)
open Checks.RealmLayout (empty)

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

theorem bindings (r : Realm) :
    [Intrinsic.EvalError,.RangeError,.ReferenceError,.SyntaxError,.TypeError,.URIError].map
      (Intrinsic.binding r) =
      [(lit "EvalError",r.errorConstructor .eval),
       (lit "RangeError",r.errorConstructor (.native .rangeError)),
       (lit "ReferenceError",r.errorConstructor (.native .referenceError)),
       (lit "SyntaxError",r.errorConstructor (.native .syntaxError)),
       (lit "TypeError",r.errorConstructor (.native .typeError)),
       (lit "URIError",r.errorConstructor (.native .uriError))] := rfl

theorem full (p : Policies) :
    let r := realm p
    ∃ a b : State, Bootstrapped r empty {} .concurrent a b ∧
      ∀ k, Resolved r a.heap b.heap k := by
  obtain ⟨a,b,run,post⟩ := Checks.RealmAudit.postcondition p
  exact ⟨a,b,run,Ecma262.Runtime.NativeErrors.resolve post⟩

/-- Either invocation at the installation checkpoint produces an object
in the defining realm, independently of the caller and this argument. -/
theorem create_all (p : Policies) (base : Nat) (caller : Realm) (recv : Value) :
    let r := realm p base
    let h := populatedErrors r base
    let fresh : ObjectId := ⟨firstFree base + 2⟩
    Runs (stageDispatch r) empty (stage r) h (.ok ()) ∧
    ∀ k : Ecma262.Runtime.NativeErrors.Kind, Installed r h k ∧
      Runs (ecmaDispatch caller) h (call (.object (k.intrinsic.get r)) recv)
        (h.set fresh (instanceCell r k)) (.ok (.object fresh)) ∧
      Runs (ecmaDispatch caller) h (construct (k.intrinsic.get r))
        (h.set fresh (instanceCell r k)) (.ok fresh) := by
  intro r h fresh
  refine ⟨execution p base,?_⟩
  intro k
  have live : Installed r h k := installed p base (registered r) (firstFree base)
    (by unfold firstFree; omega) k
  have slot : h.objects fresh = none := (free_after_errors p base).1 fresh (Nat.le_refl _)
  exact ⟨live,live.call_empty slot recv,live.construct_empty slot⟩

theorem implicit (p : Policies) (base : Nat) (δ : Dispatch) (h : Heap) (o : ObjectId)
    (fresh : h.objects o = none) (f : Fault) :
    let r := realm p base
    let cell := instanceCell r (Kind.fault f)
    Runs δ h (exposeThrow r (Program.raise (α := Value) f))
      (h.set o cell) (.error (.thrown (.object o))) ∧
    cell.base.prototype ≠ some (Kind.eval.prototype.get r) := by
  intro r cell
  refine ⟨expose_fault r .done fresh,?_⟩
  change some ((Kind.fault f).prototype.get r) ≠ some _
  rw [Kind.proto,Kind.of_fault]
  exact fun eq => no_implicit_eval p base f (Option.some.inj eq)

end Checks.NativeErrors
